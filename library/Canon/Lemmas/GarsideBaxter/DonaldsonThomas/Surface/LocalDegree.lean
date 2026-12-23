/-
The local degree of parametrised pieces of an oriented surface.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LocalSignHomology

/-!
# The degree of a parametrised piece of an oriented surface

Fix a locally consistent family `ν` of generators of the local homology of the plane and one,
`μ`, of a surface `X`.  A map `q` from an open set `V` of the plane has degree `a` when it
carries `ν` to `a • μ` at every point of `V`.  An open embedding of a connected `V` has a degree,
which is unique and not zero; so a change of parameter under which the degree does not change
preserves orientation.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_hasDegree`: open embeddings of connected sets have a
  degree.
* `GarsideBaxter.DonaldsonThomas.HasDegree.eq`: the degree is unique.
* `GarsideBaxter.DonaldsonThomas.HasDegree.isOrientationPreservingAt`: a change of parameter
  that keeps the degree preserves orientation.
-/

open AlgebraicTopology CategoryTheory Set Topology

universe u

namespace GarsideBaxter.DonaldsonThomas

variable {X : Type u} [TopologicalSpace X]

/-- The map `q` of the plane, continuous and injective on `V`, has *degree* `a` on `V` for the
families `ν` and `μ`: it carries the value of `ν` at every point of `V` to `a` times the value of
`μ` at the image. -/
def HasDegree (ν : ∀ c : ULift.{u} ℂ, homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2)
    (μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) 2) (q : ULift.{u} ℂ → X)
    (V : Set (ULift.{u} ℂ)) (a : ℤ) : Prop :=
  ∃ (hc : Continuous (V.domRestrict q)) (hi : Function.Injective (V.domRestrict q)),
    ∀ (v : V) (α : homologyAlong ℤ ({v} : Set V) 2),
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v 2).hom α
          = ν v →
        (homologyAlong.map ℤ (V.domRestrict q) hc hi v 2).hom α = a • μ (V.domRestrict q v)

variable {ν : ∀ c : ULift.{u} ℂ, homologyAlong ℤ ({c} : Set (ULift.{u} ℂ)) 2}
  {μ : ∀ x : X, homologyAlong ℤ ({x} : Set X) 2} {q : ULift.{u} ℂ → X}
  {V : Set (ULift.{u} ℂ)} {a b : ℤ}

/-- An open embedding of a connected open set of the plane has a degree. -/
theorem exists_hasDegree [T1Space X] [RegularSpace X] (hν : IsLocallyConsistent ℤ 2 ν)
    (hμ : IsLocallyConsistent ℤ 2 μ) (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hV : IsOpen V)
    (hVc : IsPreconnected V) (hq : IsOpenEmbedding (V.domRestrict q)) :
    ∃ a, HasDegree ν μ q V a := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, hq.continuous, hq.injective, fun v => v.2.elim⟩
  have : Nonempty V := ⟨⟨v₀, hv₀⟩⟩
  have hval : IsOpenEmbedding (Subtype.val : V → ULift.{u} ℂ) := hV.isOpenEmbedding_subtypeVal
  choose α hα using fun v : V =>
    (homologyAlong.bijective_map ℤ (Subtype.val : V → ULift.{u} ℂ) hval v 2).2 (ν v)
  choose β hβ using fun v : V =>
    (homologyAlong.bijective_map ℤ (V.domRestrict q) hq v 2).2 (μ (V.domRestrict q v))
  have hαc : IsLocallyConsistent ℤ 2 α := hν.of_map_eq _ hval hα
  have hβc : IsLocallyConsistent ℤ 2 β := hμ.of_map_eq _ hq hβ
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    ((hgen _).symm ▸ Submodule.mem_top :
      (homologyAlong.map ℤ (V.domRestrict q) hq.continuous hq.injective ⟨v₀, hv₀⟩ 2).hom
        (α ⟨v₀, hv₀⟩) ∈ Submodule.span ℤ {μ (V.domRestrict q ⟨v₀, hv₀⟩)})
  have hdim : Module.finrank ℝ (ULift.{u} ℂ) = 2 := by
    rw [(ULift.moduleEquiv (R := ℝ) (M := ℂ)).finrank_eq, Complex.finrank_real_complex]
  have : FiniteDimensional ℝ (ULift.{u} ℂ) := FiniteDimensional.of_finrank_eq_succ hdim
  have : PreconnectedSpace V := Subtype.preconnectedSpace hVc
  have h₀ : α ⟨v₀, hv₀⟩ = a • β ⟨v₀, hv₀⟩ := by
    apply (homologyAlong.bijective_map ℤ (V.domRestrict q) hq ⟨v₀, hv₀⟩ 2).1
    refine ha.symm.trans (Eq.trans ?_ (map_zsmul _ _ _).symm)
    rw [hβ]
    exact int_smul_eq_zsmul _ _ _
  refine ⟨a, hq.continuous, hq.injective, fun v α' hα' => ?_⟩
  obtain rfl : α' = α v :=
    (homologyAlong.bijective_map ℤ _ hval v 2).1 (hα'.trans (hα v).symm)
  have h := hαc.eq_of_eq (μ := α) (ν := fun v => a • β v)
    (fun v => ⟨hval.toOpenPartialHomeomorph (Subtype.val : V → ULift.{u} ℂ), by simp⟩)
    (by convert hβc.smul a using 2; exact (int_smul_eq_zsmul _ _ _).symm) h₀ v
  rw [h, map_zsmul, hβ]

/-- The degree restricts to smaller open sets. -/
theorem HasDegree.mono (h : HasDegree ν μ q V a) {V' : Set (ULift.{u} ℂ)} (hV' : V' ⊆ V) :
    HasDegree ν μ q V' a := by
  obtain ⟨hc, hi, h⟩ := h
  set j : V' → V := Set.inclusion hV'
  have hj : Continuous j := continuous_inclusion hV'
  have hji : Function.Injective j := Set.inclusion_injective hV'
  refine ⟨hc.comp hj, hi.comp hji, fun v α hα => ?_⟩
  refine Eq.trans ?_ (h (j v) ((homologyAlong.map ℤ j hj hji v 2).hom α)
    ((homologyAlong.map_map ℤ j hj hji _ continuous_subtype_val Subtype.val_injective v 2
      α).trans hα))
  exact (homologyAlong.map_map ℤ j hj hji _ hc hi v 2 α).symm

/-- A generator of the local homology of a surface at an interior point is not torsion: its
multiples by different integers differ. -/
theorem injective_zsmul_of_span_eq_top [T1Space X] (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤)
    (hV : IsOpen V) (hq : IsOpenEmbedding (V.domRestrict q)) (v : V) :
    Function.Injective fun r : ℤ => r • μ (V.domRestrict q v) := by
  have hdim : Module.finrank ℝ (ULift.{u} ℂ) = 2 := by
    rw [(ULift.moduleEquiv (R := ℝ) (M := ℂ)).finrank_eq, Complex.finrank_real_complex]
  have : FiniteDimensional ℝ (ULift.{u} ℂ) := FiniteDimensional.of_finrank_eq_succ hdim
  obtain ⟨κ, hκ⟩ : ∃ κ : homologyAlong ℤ ({V.domRestrict q v} : Set X) 2,
      Function.Bijective (LinearMap.toSpanSingleton ℤ _ κ) :=
    hdim ▸ homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding ℤ
      (⟨V.domRestrict q, hq.continuous⟩ : C(V, X)) hq
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, ULift.{u} ℂ)) hV.isOpenEmbedding_subtypeVal v
      isClosed_singleton
  have := ((span_singleton_eq_top_iff_bijective_smul hκ (μ (V.domRestrict q v))).1 (hgen _)).1
  exact fun r s hrs => this (((int_smul_eq_zsmul _ _ _).trans hrs).trans
    (int_smul_eq_zsmul _ _ _).symm)

/-- The degree of an open embedding of a nonempty open set is not zero. -/
theorem HasDegree.ne_zero [T1Space X] (h : HasDegree ν μ q V a)
    (hνgen : ∀ c, Submodule.span ℤ {ν c} = ⊤) (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤)
    (hV : IsOpen V) (hq : IsOpenEmbedding (V.domRestrict q)) (v : V) : a ≠ 0 := by
  rintro rfl
  obtain ⟨hc, hi, h⟩ := h
  have hval : IsOpenEmbedding (Subtype.val : V → ULift.{u} ℂ) := hV.isOpenEmbedding_subtypeVal
  obtain ⟨β, hβ⟩ :=
    (homologyAlong.bijective_map ℤ (V.domRestrict q) hq v 2).2 (μ (V.domRestrict q v))
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 ((hνgen (v : ULift.{u} ℂ)).symm ▸
    Submodule.mem_top : (homologyAlong.map ℤ Subtype.val continuous_subtype_val
      Subtype.val_injective v 2).hom β ∈ Submodule.span ℤ {ν v})
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hval v 2).2 (ν v)
  have hβα : β = m • α := by
    apply (homologyAlong.bijective_map ℤ _ hval v 2).1
    refine hm.symm.trans (Eq.trans ?_ (map_zsmul _ _ _).symm)
    rw [hα]
    exact int_smul_eq_zsmul _ _ _
  have h0 : μ (V.domRestrict q v) = 0 := by
    rw [← hβ, hβα, map_zsmul, h v α hα, zero_zsmul, zsmul_zero]
  exact one_ne_zero (injective_zsmul_of_span_eq_top hgen hV hq v
    (show (1 : ℤ) • μ (V.domRestrict q v) = (0 : ℤ) • μ (V.domRestrict q v) by
      rw [h0, zsmul_zero, zsmul_zero]))

/-- Two degrees on a nonempty open set are equal. -/
theorem HasDegree.eq [T1Space X] (h : HasDegree ν μ q V a) (h' : HasDegree ν μ q V b)
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hV : IsOpen V)
    (hq : IsOpenEmbedding (V.domRestrict q)) (v : V) : a = b := by
  obtain ⟨hc, hi, h⟩ := h
  obtain ⟨_, _, k⟩ := h'
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V → ULift.{u} ℂ)
    hV.isOpenEmbedding_subtypeVal v 2).2 (ν v)
  exact injective_zsmul_of_span_eq_top hgen hV hq v ((h v α hα).symm.trans (k v α hα))

/-- A change of parameter `g` that keeps a nonzero degree preserves orientation, for a family `ν`
on which injective continuous maps act by their local signs. -/
theorem HasDegree.isOrientationPreservingAt [T1Space X]
    (hsign : ∀ (g : ℂ → ℂ) {U : Set (ULift.{u} ℂ)}, IsOpen U → ∀ (G : U → ULift.{u} ℂ)
      (hc : Continuous G) (hi : Function.Injective G),
      (∀ v, (G v).down = g (v : ULift.{u} ℂ).down) →
      ∀ (v : U) (α : homologyAlong ℤ ({v} : Set U) 2),
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective v 2).hom α
            = ν v →
          (IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = ν (G v)) ∧
          (¬IsOrientationPreservingAt g (v : ULift.{u} ℂ).down →
            (homologyAlong.map ℤ G hc hi v 2).hom α = -ν (G v)))
    {q' : ULift.{u} ℂ → X} {V' : Set (ULift.{u} ℂ)} (h : HasDegree ν μ q V a)
    (h' : HasDegree ν μ q' V' a) (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hV : IsOpen V)
    (hq : IsOpenEmbedding (V.domRestrict q)) (hνgen : ∀ c, Submodule.span ℤ {ν c} = ⊤)
    (hV' : IsOpen V') {g : ℂ → ℂ} (G : V' → V) (hc : Continuous G) (hi : Function.Injective G)
    (hG : ∀ v : V', (G v : ULift.{u} ℂ).down = g (v : ULift.{u} ℂ).down)
    (hq' : ∀ v : V', q' (v : ULift.{u} ℂ) = q (G v)) (v : V') :
    IsOrientationPreservingAt g (v : ULift.{u} ℂ).down := by
  by_contra hnot
  have ha := h.ne_zero hνgen hgen hV hq (G v)
  obtain ⟨hqc, hqi, h⟩ := h
  obtain ⟨hqc', hqi', h'⟩ := h'
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V' → ULift.{u} ℂ)
    hV'.isOpenEmbedding_subtypeVal v 2).2 (ν v)
  have hneg := (hsign g hV' (fun v => (G v : ULift.{u} ℂ)) (continuous_subtype_val.comp hc)
    (Subtype.val_injective.comp hi) hG v α hα).2 hnot
  set β := (homologyAlong.map ℤ G hc hi v 2).hom α
  have hβ : (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective (G v)
      2).hom (-β) = ν (G v) := by
    rw [map_neg, homologyAlong.map_map]
    exact neg_eq_iff_eq_neg.2 hneg
  have h2 : (homologyAlong.map ℤ (V.domRestrict q) hqc hqi (G v) 2).hom β =
      a • μ (V.domRestrict q (G v)) := by
    rw [homologyAlong.map_map]
    have key : ∀ (F : V' → X) (hF : Continuous F) (hFi : Function.Injective F),
        F = V'.domRestrict q' →
          (homologyAlong.map ℤ F hF hFi v 2).hom α = a • μ (F v) := by
      rintro _ hF hFi rfl
      exact h' v α hα
    exact key _ _ _ (funext fun w => (hq' w).symm)
  have h1 := h (G v) (-β) hβ
  rw [map_neg, h2] at h1
  refine ha (mul_left_cancel₀ (two_ne_zero (α := ℤ)) (injective_zsmul_of_span_eq_top hgen hV hq
    (G v) ?_))
  show (2 * a) • μ (V.domRestrict q (G v)) = (2 * 0 : ℤ) • μ (V.domRestrict q (G v))
  rw [mul_zero, zero_zsmul, two_mul, add_zsmul]
  nth_rewrite 1 [← h1]
  exact neg_add_cancel _

end GarsideBaxter.DonaldsonThomas
