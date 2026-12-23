/-
The pull-back on the K-theory of the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FrameCharacters
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedMaps
import Canon.Lemmas.FurtherNotions.HilbertAction.PullBackForms
import Canon.FurtherNotions.HilbertAction

/-!
# The pull-back on the K-theory

The correspondences of the nested Hilbert schemes pull classes back by a linear map with given
values at the tensor powers of the dual of the tautological bundle.  It is the pull-back of the
K-theory: it takes the class of every equivariant vector bundle to that of its pull-back.

## Main results

* `FurtherNotions.HilbertAction.forall_sheafClass_forms_iff`: the linear map.
* `FurtherNotions.HilbertAction.isNestedCorrespondence_iff_pullBack`: the correspondences.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site GradedModule YoungDiagram FurtherNotions.HilbertAction

variable {s s' : Finset ℕ} {E : Site s ⥤ ModuleCat.{0} ℂ}

/-- A vector bundle has a homogeneous frame near a point. -/
theorem IsVectorBundle.exists_isFrameNear (hE : IsCoherent E)
    (hE' : IsVectorBundle hE.isQuasiCoherent)
    (A : Site s) (ε : Functions A.chart →ₐ[ℂ] ℂ) :
    ∃ (n : ℕ) (w : Fin n → ℤ × ℤ) (x : ∀ i, E.obj (A.up (w i))),
      IsFrameNear ε fun i => Sections.of hE.isQuasiCoherent A (w i) (x i) := by
  obtain ⟨m, w, x, hx⟩ := hE.finite A
  have hspan : Submodule.span (Functions A.chart)
      (Set.range fun i => Sections.of hE.isQuasiCoherent A (w i) (x i)) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    induction y using Sections.induction_on with
    | zero => exact zero_mem _
    | of v y =>
      obtain ⟨f, rfl⟩ := hx v y
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [Sections.of_map (f i) rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  have := hE' A
  obtain ⟨n, a, h⟩ := Supplements.exists_isFrameNear (ε := ε) _ hspan
  exact ⟨n, w ∘ a, fun i => x (a i), h⟩

variable {h : s ⊆ s'} {G : Site s' ⥤ ModuleCat.{0} ℂ} {c : FixedFlag s} {c' : FixedFlag s'}

theorem filter_frames (hc : c.1 ⊆ c'.1) :
    c'.frames.filter (fun B => B.card ∈ s) = c.frames := by
  ext B
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hB, hs⟩
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hB
    rw [← c.2.2, Finset.mem_image] at hs
    obtain ⟨ν, hν, hs⟩ := hs
    refine Finset.mem_image.2 ⟨ν, hν, ?_⟩
    rcases c'.2.1.total (hc hν) hμ with h | h
    · exact Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.2 h) hs.ge
    · exact (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.2 h) hs.le).symm
  · intro hB
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hB
    exact ⟨Finset.mem_image_of_mem _ (hc hν), c.2.2 ▸ Finset.mem_image_of_mem _ hν⟩

theorem forgetSite_eq (h : s ⊆ s') {A : Site s'} {B : Site s} (hc : c.1 ⊆ c'.1)
    (hA : A.chart = c'.frames) (hB : B.chart = c.frames) (hAB : A.weight = B.weight) :
    forgetSite h A = B :=
  Prod.ext (Subtype.ext <| (congrArg (Finset.filter fun B : Finset (ℕ × ℕ) => B.card ∈ s)
    hA).trans <|
    (filter_frames hc).trans hB.symm) hAB

variable {K : Type*} [Field K] {q t : K}

/-- **The Euler characteristic of the pull-back of a vector bundle** near a fixed point is that of
the structure sheaf, multiplied with the same number as for the vector bundle. -/
theorem PullMap.IsPullBack.exists_character_eq_mul (c : FixedFlag s)
    (hE : IsCoherent E) (hE' : IsVectorBundle hE.isQuasiCoherent) (hG : IsCoherent G)
    {φ : PullMap h E G} (hφ : φ.IsPullBack hE.isQuasiCoherent hG.isQuasiCoherent) : ∃ r : K,
      (∀ e, IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e →
        e (c.degrees ⋙ E) = r * e (c.degrees ⋙ structureSheaf s)) ∧
      ∀ (c' : FixedFlag s') (e), c.1 ⊆ c'.1 →
        IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c'.eval ∅ e →
          e (c'.degrees ⋙ G) = r * e (c'.degrees ⋙ structureSheaf s') := by
  obtain ⟨B, hB, hB₀⟩ : ∃ B : Site s, B.chart = c.frames ∧ B.weight = 0 := ⟨c.site 0, rfl, rfl⟩
  obtain ⟨n, w, x, hx⟩ := hE'.exists_isFrameNear hE B (c.eval.comp (res hB.subset))
  refine ⟨_, fun e he => FixedFlag.character_eq_mul hB hB₀ he (fun _ => rfl) hE hx,
    fun c' e hc he => ?_⟩
  obtain ⟨A, hA, hA₀⟩ : ∃ A : Site s', A.chart = c'.frames ∧ A.weight = 0 :=
    ⟨c'.site 0, rfl, rfl⟩
  obtain rfl := forgetSite_eq h hc hA hB (hA₀.trans hB₀.symm)
  have h₁ := hx.baseChange (ε' := c'.eval.comp (res hA.subset)) (hφ A) fun f => by
    refine DFunLike.congr_fun (f := (c'.eval.comp (res hA.subset)).comp
      (res (forgetSite_subset h A))) (algHom_ext fun B m b => ?_) f
    simp only [AlgHom.comp_apply, res_coeff, FixedFlag.eval_coeff]
  have h₂ : (φ.sections hE.isQuasiCoherent hG.isQuasiCoherent A ∘ fun i =>
      Sections.of hE.isQuasiCoherent (forgetSite h A) (w i) (x i)) = fun i =>
        Sections.of hG.isQuasiCoherent A (w i) (φ.appUp A (w i) (x i)) :=
    funext fun i => φ.sectionsHom_of _ _ A (w i) (x i)
  rw [h₂] at h₁
  exact FixedFlag.character_eq_mul hA hA₀ he (fun _ => rfl) hG h₁

variable [CharZero K]

/-- The class of a sheaf with the values of a combination of tensor powers of the tautological
bundle. -/
theorem sheafClass_eq_sum_forms (hqt : AlgebraicIndependent ℚ ![q, t]) {d : ℕ} (hd : d ∈ s)
    {F : Site s ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) (p : Polynomial K)
    (h : ∀ (c : FixedFlag s) (e : (Degree (piece c.frames) ⥤ ModuleCat.{0} ℂ) → K),
      IsCharacter (fun w : ℤ × ℤ => q ^ w.1 * t ^ w.2) c.eval ∅ e → ∃ B : c.frames, B.1.card = d ∧
        e (c.degrees ⋙ F) = p.eval (∑ b ∈ B.1, q ^ b.2 * t ^ b.1) *
          e (c.degrees ⋙ structureSheaf s)) :
    sheafClass q t F =
      ∑ k ∈ p.support, p.coeff k • sheafClass q t ((forms d)^[k] (structureSheaf s)) := by
  classical
  have := Fintype.ofFinite (FixedFlag s)
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt s
  have hO := isCoherent_structureSheaf s
  have h₁ {F} (hF : IsCoherent F) := (isAdditive_sheafClass (q := q) (t := t) s).eq_sum_skyscraper
    hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2) hF
  have h₂ (k : ℕ) : p.coeff k • sheafClass q t ((forms d)^[k] (structureSheaf s)) =
      ∑ c, (p.coeff k * χ c ((forms d)^[k] (structureSheaf s))) • sheafClass q t c.skyscraper := by
    rw [h₁ (hO.iterate_forms hd k), Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_smul _ _ _
  rw [h₁ hF, Finset.sum_congr rfl fun k _ => h₂ k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨e, he, hχe⟩ := (hχ c).1.exists_isCharacter hqt (hχ c).2.2
  obtain ⟨B, hB, hF'⟩ := h c e he
  rw [hχe _ hF, hF', ← hχe _ hO, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hχ _).1.eq_iterate_forms (hχ _).2.1 hO hd B hB, sum_degree, smul_eq_mul, mul_assoc]

variable {d : ℕ} {E : Site {d} ⥤ ModuleCat.{0} ℂ} {G : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ}
  {h : {d} ⊆ ({d, d + 1} : Finset ℕ)}

/-- **The pull-back on the K-theory** takes the class of a vector bundle to that of its pull-back,
if this is so for the powers of the dual of the tautological bundle. -/
theorem pull_sheafClass (hqt : AlgebraicIndependent ℚ ![q, t])
    {pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1}}
    (hpull : ∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
      sheafClass q t ((forms d)^[k] (structureSheaf _)))
    (hE : IsCoherent E) (hE' : IsVectorBundle hE.isQuasiCoherent) (hG : IsCoherent G)
    {φ : PullMap h E G} (hφ : φ.IsPullBack hE.isQuasiCoherent hG.isQuasiCoherent) :
    pull (sheafClass q t E) = sheafClass q t G := by
  classical
  choose r hr hr' using fun ν : ofCard d =>
    hφ.exists_character_eq_mul (q := q) (t := t) (diagramFlag ν) hE hE' hG
  let a (ν : ofCard d) : K := ∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1
  have ha : Function.Injective a := (injective_sum_cells hqt).comp Subtype.val_injective
  have hp (ν : ofCard d) : r ν = (Lagrange.interpolate Finset.univ a r).eval (a ν) :=
    (Lagrange.eval_interpolate_at_node r ha.injOn (Finset.mem_univ ν)).symm
  rw [sheafClass_eq_sum_forms hqt (Finset.mem_singleton_self d) hE
      (Lagrange.interpolate Finset.univ a r) fun c e he => ?_, map_sum,
    sheafClass_eq_sum_forms hqt (h (Finset.mem_singleton_self d)) hG
      (Lagrange.interpolate Finset.univ a r) fun c e he => ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hpull]
  · obtain ⟨⟨ν, μ⟩, rfl⟩ := bijective_coverFlag.2 c
    exact ⟨⟨_, mem_frames (mem_coverFlag.2 (.inl rfl))⟩, mem_ofCard.1 ν.2, (hr' ν _ e
      (Finset.singleton_subset_iff.2 (mem_coverFlag.2 (.inl rfl))) he).trans (by rw [hp])⟩
  · obtain ⟨ν, rfl⟩ := bijective_diagramFlag.2 c
    exact ⟨⟨_, mem_frames (Finset.mem_singleton_self ν.1)⟩, mem_ofCard.1 ν.2,
      (hr ν e he).trans (by rw [hp])⟩

end Supplements.HilbertKTheory

namespace FurtherNotions.HilbertAction

open Supplements Supplements.HilbertKTheory

variable {K : Type*} [Field K] [CharZero K] {q t : K}

theorem singleton_subset_pair (d : ℕ) : {d} ⊆ ({d, d + 1} : Finset ℕ) := by simp

/-- **The pull-back to the nested Hilbert scheme**: a linear map takes the classes of the tensor
powers of the dual of the tautological bundle to the same powers over the pairs exactly if it takes
the class of every equivariant vector bundle to that of its pull-back. -/
theorem forall_sheafClass_forms_iff (hqt : AlgebraicIndependent ℚ ![q, t]) {d : ℕ}
    {pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1}} :
    (∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
      sheafClass q t ((forms d)^[k] (structureSheaf _))) ↔
    ∀ {E G} (hE : IsCoherent E) (hG : IsCoherent G) (φ : PullMap (singleton_subset_pair d) E G),
      IsVectorBundle hE.isQuasiCoherent → φ.IsPullBack hE.isQuasiCoherent hG.isQuasiCoherent →
        pull (sheafClass q t E) = sheafClass q t G := by
  refine ⟨fun H E G hE hG φ hE' hφ => pull_sheafClass hqt H hE hE' hG hφ, fun H k => ?_⟩
  obtain ⟨hE, hG, φ, hE', hφ⟩ := exists_isPullBack_iterate_forms (singleton_subset_pair d)
    (Finset.mem_singleton_self d) k
  exact H hE hG φ hE' hφ

/-- **The correspondences of the nested Hilbert schemes**: the pull-back takes the class of every
equivariant vector bundle to that of its pull-back. -/
theorem isNestedCorrespondence_iff_pullBack (hqt : AlgebraicIndependent ℚ ![q, t]) (m : ℤ)
    (P : Module.End K (HilbertKTheory q t)) :
    IsNestedCorrespondence q t m P ↔ ∀ d : ℕ,
      ∃ (pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1})
        (L : KTheory q t {d, d + 1} ≃ₗ[K] KTheory q t {d, d + 1})
        (push : KTheory q t {d, d + 1} →ₗ[K] KTheory q t {d + 1}),
      (∀ {E G} (hE : IsCoherent E) (hG : IsCoherent G) (φ : PullMap (singleton_subset_pair d) E G),
        IsVectorBundle hE.isQuasiCoherent → φ.IsPullBack hE.isQuasiCoherent hG.isQuasiCoherent →
          pull (sheafClass q t E) = sheafClass q t G) ∧
      (∀ F, IsCoherent F → L (sheafClass q t (lineForms d F)) = sheafClass q t F ∧
        push (sheafClass q t F) = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) ∧
      ∀ c, P (.of _ d c) = .of _ (d + 1) (push ((L ^ m) (pull c))) := by
  simp only [IsNestedCorrespondence, forall_sheafClass_forms_iff hqt]

end FurtherNotions.HilbertAction

end
