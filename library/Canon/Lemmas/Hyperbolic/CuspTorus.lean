/-
A rank two cusp of a complete hyperbolic structure is the product of a torus and a ray.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The topology of a rank two cusp

Let `S` be a complete hyperbolic structure with group `Γ`, and let two elements of `Γ` be, in a
Möbius coordinate `g`, the translations by two complex numbers `w₁`, `w₂` that are linearly
independent over `ℝ`. Suppose that two points of the closed horoball `{(z, t) | 1 ≤ t}` of this
coordinate have the same image in the quotient only if they differ by a translation by an
integer combination of `w₁` and `w₂`.

* `Hyperbolic.CompleteStructure.exists_isClosedEmbedding_torus_prod_Ici`: the map
  `(e^{2πix}, e^{2πiy}, t) ↦ [g (x w₁ + y w₂, t)]` is a closed embedding of the product of the
  torus and the ray `[1, ∞)` into the quotient, whose image is the image of the horoball.

The proof that the map is closed uses that a point far up in the horoball is moved by little by
an element of `Γ`, so that it has no translate in a given compact set.
-/

open Set Matrix

noncomputable section

/-- The map `x ↦ e^{2πix}` from the line onto the circle is an open quotient map. -/
theorem Circle.isOpenQuotientMap_exp_two_pi_mul :
    IsOpenQuotientMap fun x : ℝ => Circle.exp (2 * Real.pi * x) := by
  refine ⟨fun u => ?_, by fun_prop, ?_⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine ⟨θ / (2 * Real.pi), ?_⟩
    congr 1
    field_simp
  · exact Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Every compact subset of the quotient lies in the image of a compact subset of `H³`. -/
theorem exists_isCompact_subset_proj_image {K : Set X} (hK : IsCompact K) :
    ∃ K' : Set UpperHalfSpace, IsCompact K' ∧ K ⊆ S.proj '' K' := by
  set c : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  have hopen : ∀ n : ℕ, IsOpen (S.proj '' Metric.ball c n) :=
    fun n => S.proj_isOpenMap _ Metric.isOpen_ball
  have hcover : K ⊆ ⋃ n : ℕ, S.proj '' Metric.ball c n := by
    intro x _
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist p c)
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hopen hcover
  obtain ⟨N, hN⟩ := t.exists_le
  refine ⟨Metric.closedBall c N, isCompact_closedBall c N, fun x hx => ?_⟩
  obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨q, Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (Nat.cast_le.2 (hN n hn)) hq), rfl⟩

/-- A space with a complete hyperbolic structure is locally compact. -/
theorem weaklyLocallyCompactSpace (S : CompleteStructure X) : WeaklyLocallyCompactSpace X :=
  IsOpenQuotientMap.weaklyLocallyCompactSpace
    (f := S.proj) ⟨S.proj_surj, S.proj_continuous, S.proj_isOpenMap⟩

variable {S}

/-- A rank two cusp is the product of a torus and a ray. Let two elements of the group be the
translations by `w₁`, `w₂` in the coordinate `g`, with `w₁`, `w₂` linearly independent over `ℝ`,
and suppose that two points of the closed horoball of height one of this coordinate have the same
image in the quotient only if they differ by a translation by some `m w₁ + n w₂`. Then
`(e^{2πix}, e^{2πiy}, t) ↦ [g (x w₁ + y w₂, t)]` is a closed embedding of the product of two
circles and the ray `[1, ∞)` into the quotient, onto the image of the horoball. -/
theorem exists_isClosedEmbedding_torus_prod_Ici [T2Space X]
    {g : SpecialLinearGroup (Fin 2) ℂ} {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w₁ w₂ : ℂ}
    (hγ₁ : γ₁ ∈ S.Γ) (hγ₂ : γ₂ ∈ S.Γ)
    (h₁ : ∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p)
    (h₂ : ∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p)
    (hli : LinearIndependent ℝ ![w₁, w₂])
    (hinj : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t → S.proj (g • p) = S.proj (g • q) →
      ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t) :
    ∃ G : Circle × Circle × Ici (1 : ℝ) → X, Topology.IsClosedEmbedding G ∧
      range G = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ∧
      ∀ (x y : ℝ) (t : Ici (1 : ℝ)),
        G (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y), t) =
          S.proj (g • UpperHalfSpace.mk (x * w₁ + y * w₂) t (lt_of_lt_of_le one_pos t.2)) := by
  have := S.weaklyLocallyCompactSpace
  -- the parametrisation of the horoball
  set P : ℝ × ℝ × Ici (1 : ℝ) → UpperHalfSpace := fun a =>
    UpperHalfSpace.mk (a.1 * w₁ + a.2.1 * w₂) a.2.2 (lt_of_lt_of_le one_pos a.2.2.2) with hP
  have hPt : ∀ a, 1 ≤ (P a).t := fun a => a.2.2.2
  have hPcont : Continuous P := Continuous.subtype_mk (by fun_prop) _
  set F : C(ℝ × ℝ × Ici (1 : ℝ), X) :=
    ⟨fun a => S.proj (g • P a), S.proj_continuous.comp ((continuous_const_smul g).comp hPcont)⟩
    with hF
  set q : ℝ × ℝ × Ici (1 : ℝ) → Circle × Circle × Ici (1 : ℝ) :=
    Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x))
      (Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x)) id) with hq
  have hqo : IsOpenQuotientMap q :=
    Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap
      (Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap IsOpenQuotientMap.id)
  -- two parameters with the same image under `q` differ by integers
  have hqiff : ∀ a b : ℝ × ℝ × Ici (1 : ℝ), q a = q b ↔
      ∃ m n : ℤ, b.1 = a.1 + m ∧ b.2.1 = a.2.1 + n ∧ b.2.2 = a.2.2 := by
    intro a b
    have hexp : ∀ x y : ℝ, Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔
        ∃ m : ℤ, y = x + m := by
      intro x y
      rw [Circle.exp_eq_exp]
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        have h : 2 * Real.pi * (x - y - m) = 0 := by linarith
        have h' := (mul_eq_zero.1 h).resolve_left hpi.ne'
        push_cast
        linarith
      · rintro ⟨m, rfl⟩
        exact ⟨-m, by push_cast; ring⟩
    change (Circle.exp (2 * Real.pi * a.1), Circle.exp (2 * Real.pi * a.2.1), a.2.2) =
      (Circle.exp (2 * Real.pi * b.1), Circle.exp (2 * Real.pi * b.2.1), b.2.2) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, hexp, hexp]
    constructor
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, ht⟩
      exact ⟨m, n, hm, hn, ht.symm⟩
    · rintro ⟨m, n, hm, hn, ht⟩
      exact ⟨⟨m, hm⟩, ⟨n, hn⟩, ht.symm⟩
  -- the parametrisation is compatible with the translations
  have hFq : ∀ a b : ℝ × ℝ × Ici (1 : ℝ), F a = F b ↔ q a = q b := by
    intro a b
    rw [hqiff]
    constructor
    · intro hab
      obtain ⟨m, n, hz, ht⟩ := hinj (P a) (P b) (hPt a) (hPt b) hab
      simp only [hP, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at hz ht
      have h0 : ((b.1 - a.1 - m : ℝ) : ℂ) * w₁ + ((b.2.1 - a.2.1 - n : ℝ) : ℂ) * w₂ = 0 := by
        push_cast
        linear_combination hz
      rw [LinearIndependent.pair_iff] at hli
      obtain ⟨hm, hn⟩ := hli (b.1 - a.1 - m) (b.2.1 - a.2.1 - n) (by simpa using h0)
      exact ⟨m, n, by linarith, by linarith, Subtype.ext ht⟩
    · rintro ⟨m, n, hm, hn, ht⟩
      have hmem : γ₁ ^ m * γ₂ ^ n ∈ S.Γ := S.Γ.mul_mem (S.Γ.zpow_mem hγ₁ m) (S.Γ.zpow_mem hγ₂ n)
      have hb : g • P b = (γ₁ ^ m * γ₂ ^ n) (g • P a) := by
        rw [zpow_mul_zpow_apply_smul h₁ h₂]
        congr 1
        apply UpperHalfSpace.ext
        · simp only [hP, UpperHalfSpace.mk_z, UpperHalfSpace.shift, hm, hn]
          push_cast
          ring
        · simp only [hP, UpperHalfSpace.mk_t, UpperHalfSpace.shift, ht]
      change S.proj (g • P a) = S.proj (g • P b)
      rw [hb, S.proj_apply_of_mem hmem]
  set qc : C(ℝ × ℝ × Ici (1 : ℝ), Circle × Circle × Ici (1 : ℝ)) := ⟨q, hqo.continuous⟩ with hqc
  have hqm : Topology.IsQuotientMap qc := hqo.isQuotientMap
  have hfac : Function.FactorsThrough F qc := fun a b hab => (hFq a b).2 hab
  set G : C(Circle × Circle × Ici (1 : ℝ), X) := hqm.lift F hfac with hG
  have hGq : ∀ a, G (q a) = F a := fun a =>
    congrArg (fun f : C(ℝ × ℝ × Ici (1 : ℝ), X) => f a) (hqm.lift_comp F hfac)
  have hGinj : Function.Injective G := by
    intro c d hcd
    obtain ⟨a, rfl⟩ := hqo.surjective c
    obtain ⟨b, rfl⟩ := hqo.surjective d
    rw [hGq, hGq] at hcd
    exact (hFq a b).1 hcd
  -- the image
  have hrange : range G = S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := hqo.surjective c
      rw [hGq]
      exact ⟨g • P a, ⟨P a, hPt a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, p.z = x * w₁ + y * w₂ := by
        set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hB
        have hz := B.sum_repr p.z
        rw [Fin.sum_univ_two, hB, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
        exact ⟨_, _, hz.symm⟩
      refine ⟨q (x, y, ⟨p.t, hp⟩), ?_⟩
      rw [hGq]
      change S.proj (g • P (x, y, ⟨p.t, hp⟩)) = _
      congr 2
      apply UpperHalfSpace.ext
      · simp only [hP, UpperHalfSpace.mk_z, hxy]
      · simp only [hP, UpperHalfSpace.mk_t]
  -- properness
  have hw₁ : w₁ ≠ 0 := by simpa using hli.ne_zero 0
  have hproper : IsProperMap G := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨G.continuous, fun K hK => ?_⟩
    obtain ⟨K', hK', hKK'⟩ := S.exists_isCompact_subset_proj_image hK
    obtain ⟨T, hT, hnot⟩ := S.exists_forall_lt_t_apply_notMem (m := ⟨γ₁, hγ₁⟩) hw₁ h₁ hK'
    have hcomp : IsCompact ((univ : Set Circle) ×ˢ (univ : Set Circle) ×ˢ
        ((Subtype.val : Ici (1 : ℝ) → ℝ) ⁻¹' Icc 1 T)) :=
      isCompact_univ.prod (isCompact_univ.prod
        ((isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc))
    refine hcomp.of_isClosed_subset (hK.isClosed.preimage G.continuous) fun c hc => ?_
    obtain ⟨a, rfl⟩ := hqo.surjective c
    refine ⟨mem_univ _, mem_univ _, a.2.2.2, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hc' : F a ∈ K := by
      rw [← hGq]
      exact hc
    obtain ⟨k, hk, hkF⟩ := hKK' hc'
    obtain ⟨γ, hγ, hγk⟩ := S.proj_eq_iff_exists_mem.1 hkF.symm
    exact hnot (P a) hlt γ hγ (hγk ▸ hk)
  refine ⟨G, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap G.continuous hGinj
    hproper.isClosedMap, hrange, fun x y t => ?_⟩
  exact hGq (x, y, t)

end CompleteStructure

end Hyperbolic
