/-
Monodromies of the curves on tori in a covering with commutative group.
-/
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Kirby.CableSpace.Classes

/-!
# Monodromies on tori

In a covering with commutative group a closed curve of period one has one monodromy, which only
depends on the curve up to homotopy.  On a torus the monodromy of the line of slopes `(m, l)` is
`g₁ ^ m * g₂ ^ l` for the monodromies `g₁`, `g₂` of the two circles.  For an exterior of a link of
the three-sphere in the base, the parallels have the monodromies given by the linking matrix.

## Main definitions

* `FloerLinks.Greene.HasMonodromy`: the monodromy of a closed curve.

## Main results

* `FloerLinks.Greene.HasMonodromy.torus`: lines on a torus.
* `FloerLinks.Greene.monodromy_parallel_of_isEmbedding`: parallels.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Topology

noncomputable section

namespace FloerLinks.Greene

variable {F A G : Type} [TopologicalSpace F] [TopologicalSpace A]
  [CommGroup G] [MulAction G F] {q : F → A} {f f' : ℝ → A} {g g' : G}

/-- The closed curve `f` of period one has the monodromy `g` in the covering `q`: a lift advances
by `g` over a period. -/
def HasMonodromy (q : F → A) (f : ℝ → A) (g : G) : Prop :=
  ∃ Λ : C(ℝ, F), (∀ x, q (Λ x) = f x) ∧ ∀ x, Λ (x + 1) = g • Λ x

/-- A continuous closed curve has a monodromy. -/
theorem exists_hasMonodromy (hq : IsQuotientCoveringMap q G) (hf : Continuous f)
    (hper : Periodic f 1) : ∃ g : G, HasMonodromy q f g := by
  obtain ⟨Λ, g, hΛ, hg⟩ := hq.exists_monodromy ⟨f, hf⟩ hper
  exact ⟨g, Λ, hΛ, hg⟩

/-- Homotopic closed curves have one monodromy. -/
theorem HasMonodromy.eq_of_homotopy (hq : IsQuotientCoveringMap q G) (H : I × ℝ → A)
    (hH : Continuous H) (hper : ∀ s x, H (s, x + 1) = H (s, x)) (h₀ : ∀ x, H (0, x) = f x)
    (h₁ : ∀ x, H (1, x) = f' x) (hg : HasMonodromy q f g) (hg' : HasMonodromy q f' g') :
    g = g' := by
  obtain ⟨Λ, hΛ, ht⟩ := hg
  obtain ⟨Λ', hΛ', ht'⟩ := hg'
  exact hq.monodromy_eq_of_homotopy ⟨H, hH⟩ hper (fun x => (hΛ x).trans (h₀ x).symm) ht
    (fun x => (hΛ' x).trans (h₁ x).symm) ht'

/-- The monodromy of a closed curve is unique. -/
theorem HasMonodromy.eq (hq : IsQuotientCoveringMap q G) (hg : HasMonodromy q f g)
    (hg' : HasMonodromy q f g') : g = g' := by
  obtain ⟨Λ, hΛ, ht⟩ := hg
  refine HasMonodromy.eq_of_homotopy hq (fun p => q (Λ p.2))
    (hq.isCoveringMap.continuous.comp (by fun_prop)) (fun s x => ?_) hΛ hΛ ⟨Λ, hΛ, ht⟩ hg'
  show q (Λ (x + 1)) = q (Λ x)
  rw [ht, hq.map_smul]

/-- A constant curve has trivial monodromy. -/
theorem hasMonodromy_const (hq : IsQuotientCoveringMap q G) (a : A) :
    HasMonodromy q (fun _ => a) (1 : G) := by
  obtain ⟨e, he⟩ := hq.surjective a
  exact ⟨ContinuousMap.const ℝ e, fun _ => he, fun _ => (one_smul G e).symm⟩

/-- A lift over one period determines the monodromy. -/
theorem hasMonodromy_of_lift (hq : IsQuotientCoveringMap q G) {Λ : C(ℝ, F)}
    (hΛ : ∀ x, q (Λ x) = f x) (hper : Periodic f 1) (h1 : Λ 1 = g • Λ 0) :
    HasMonodromy q f g := by
  refine ⟨Λ, hΛ, fun x => ?_⟩
  obtain ⟨c, hc⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq Λ
    (Λ.comp ⟨fun y => y + 1, by fun_prop⟩) (fun y => by simp [hΛ, hper y])
  have h0 : c • Λ 0 = g • Λ 0 := (hc 0).trans (by simp [h1])
  rw [← hq.eq_of_smul_eq_smul h0]
  exact (hc x).symm

/-- **Lines on a torus**: the monodromy of the line of slopes `(m, l)` through `(a, b)`. -/
theorem HasMonodromy.torus (hq : IsQuotientCoveringMap q G) (τ : C(ℝ × ℝ, A))
    (h₁ : ∀ x y, τ (x + 1, y) = τ (x, y)) (h₂ : ∀ x y, τ (x, y + 1) = τ (x, y)) {g₁ g₂ : G}
    (hg₁ : HasMonodromy q (fun x => τ (x, 0)) g₁) (hg₂ : HasMonodromy q (fun y => τ (0, y)) g₂)
    (m l : ℤ) (a b : ℝ) :
    HasMonodromy q (fun x => τ (m * x + a, l * x + b)) (g₁ ^ m * g₂ ^ l) := by
  have := hq.toContinuousConstSMul
  obtain ⟨Φ, hΦ⟩ := hq.exists_lift_of_contractibleSpace τ
  have hshift : ∀ d : ℝ × ℝ, (∀ p, τ (p + d) = τ p) → ∃ c : G, ∀ p, Φ (p + d) = c • Φ p := by
    intro d hd
    obtain ⟨c, hc⟩ := Topology.RelCWComplex.exists_smul_eq_of_comp_eq hq Φ
      (Φ.comp ⟨fun p => p + d, by fun_prop⟩) (fun p => by simp [hΦ, hd p])
    exact ⟨c, fun p => (hc p).symm⟩
  have hd₁ : ∀ p : ℝ × ℝ, τ (p + (1, 0)) = τ p := fun p =>
    (congrArg τ (Prod.ext rfl (add_zero p.2) : p + (1, 0) = (p.1 + 1, p.2))).trans (h₁ p.1 p.2)
  have hd₂ : ∀ p : ℝ × ℝ, τ (p + (0, 1)) = τ p := fun p =>
    (congrArg τ (Prod.ext (add_zero p.1) rfl : p + (0, 1) = (p.1, p.2 + 1))).trans (h₂ p.1 p.2)
  obtain ⟨c₁, hc₁⟩ := hshift _ hd₁
  obtain ⟨c₂, hc₂⟩ := hshift _ hd₂
  obtain rfl : c₁ = g₁ := HasMonodromy.eq hq
    ⟨Φ.comp ⟨fun x => (x, 0), by fun_prop⟩, fun x => hΦ _, fun x => by simpa using hc₁ (x, 0)⟩ hg₁
  obtain rfl : c₂ = g₂ := HasMonodromy.eq hq
    ⟨Φ.comp ⟨fun y => (0, y), by fun_prop⟩, fun x => hΦ _, fun y => by simpa using hc₂ (0, y)⟩ hg₂
  have hm : ∀ (c : G) (d : ℝ × ℝ), (∀ p, Φ (p + d) = c • Φ p) →
      ∀ (k : ℤ) p, Φ (p + (k : ℝ) • d) = c ^ k • Φ p := by
    intro c d hd k
    induction k using Int.induction_on with
    | zero => intro p; simp
    | succ i ih =>
      intro p
      rw [show p + ((i + 1 : ℤ) : ℝ) • d = p + ((i : ℤ) : ℝ) • d + d by
        push_cast; rw [add_smul, one_smul, add_assoc], hd, ih, smul_smul, zpow_add_one, mul_comm]
    | pred i ih =>
      intro p
      have h := hd (p + ((-i - 1 : ℤ) : ℝ) • d)
      rw [show p + ((-i - 1 : ℤ) : ℝ) • d + d = p + ((-i : ℤ) : ℝ) • d by
        push_cast; rw [sub_smul, one_smul]; abel, ih] at h
      rw [zpow_sub_one, mul_comm, ← smul_smul, h, inv_smul_smul]
  refine ⟨Φ.comp ⟨fun x => ((m : ℝ) * x + a, (l : ℝ) * x + b), by fun_prop⟩, fun x => hΦ _,
    fun x => ?_⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [show ((m : ℝ) * (x + 1) + a, (l : ℝ) * (x + 1) + b) =
      ((m : ℝ) * x + a, (l : ℝ) * x + b) + (l : ℝ) • ((0 : ℝ), (1 : ℝ)) +
        (m : ℝ) • ((1 : ℝ), (0 : ℝ)) by simp [mul_add]; constructor <;> ring,
    hm _ _ hc₁, hm _ _ hc₂, smul_smul]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Linking**: for an exterior of a link of the three-sphere in the base of a covering, the
monodromy of a parallel is the product of those of the meridians to the powers given by the
linking matrix. -/
theorem monodromy_parallel_of_isEmbedding (N : Knot.Tube L)
    (hN : N.PreservesOrientation (Manifold.sphereOrientation 3)) (j : ↥N.exterior → A)
    (hj : IsEmbedding j) (hq : IsQuotientCoveringMap q G) {μ lam : Fin n → G}
    (m p : Fin n → ℝ → ↥N.exterior)
    (hm : ∀ i x, (m i x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N i (0, Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)))
    (hp : ∀ i x, (p i x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N i (2 * Real.pi * x, 1))
    (hμ : ∀ i, HasMonodromy q (fun x => j (m i x)) (μ i))
    (hlam : ∀ i, HasMonodromy q (fun x => j (p i x)) (lam i)) (i : Fin n) :
    lam i = ∏ l, μ l ^ L.linkingMatrix (fun l => (N.corePair l).sphereLinkingNumber 0 1) i l := by
  have hinv : ∀ (c : G) (e : F), q (c • e) = q e := fun c e => hq.map_smul c
  have := hq.toContinuousConstSMul
  let e : ↥N.exterior ≃ₜ ↥(range j) := hj.toHomeomorph
  have hQ := (hq.preimageSubMulAction hinv (range j)).homeomorph_comp e.symm
  have hlift : ∀ (f : ℝ → ↥N.exterior) (g : G), HasMonodromy q (fun x => j (f x)) g →
      ∃ Λ : C(ℝ, MulAction.preimageSubMulAction hinv (range j)),
        (∀ x, e.symm ⟨q (Λ x).1, (Λ x).2⟩ = f x) ∧ ∀ x, Λ (x + 1) = g • Λ x := by
    rintro f g ⟨Λ, hΛ, ht⟩
    refine ⟨⟨fun x => ⟨Λ x, show q (Λ x) ∈ range j from hΛ x ▸ mem_range_self _⟩, by fun_prop⟩,
      fun x => ?_, fun x => Subtype.ext (ht x)⟩
    rw [e.symm_apply_eq]
    exact Subtype.ext (hΛ x)
  choose M hM hMt using fun i => hlift _ _ (hμ i)
  choose P hP hPt using fun i => hlift _ _ (hlam i)
  exact N.monodromy_parallel_eq_prod_zpow hN hQ (μ := M) (Λ := P) (s := μ) (t := lam)
    (fun i x => (congrArg Subtype.val (hM i x)).trans (hm i x)) hMt
    (fun i x => (congrArg Subtype.val (hP i x)).trans (hp i x)) hPt i

end FloerLinks.Greene

end
