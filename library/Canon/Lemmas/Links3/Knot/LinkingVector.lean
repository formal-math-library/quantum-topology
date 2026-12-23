/-
The homomorphism of the group of a link to `ℤⁿ` given by the linking numbers with the components.
-/
import Canon.Knot.Complement
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.TopologicalTheories.Rank.Model.SmoothLoop
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.GaussFormula

/-!
# Linking numbers with the components of a link

Let `L` be a link with `n` components in `ℝ³`.  The linking numbers of a closed curve in the
complement of `L` with the components define a homomorphism of the group of `L` to `ℤⁿ`
(`Published3.LinkingVector.exists_hom`), and there is only one homomorphism with these values on
smooth closed curves (`Published3.LinkingVector.hom_unique`).
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published3.LinkingVector

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (x : L.complement)

/-- The linking homomorphism of a component, on the class of a loop traced by a continuously
differentiable closed curve, is the linking number. -/
theorem toAdd_componentLinkingHom (i : Fin n) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Path x x}
    (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic γ (2 * Real.pi))
    (hℓ : ∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    Multiplicative.toAdd (L.componentLinkingHom i x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))) = Knot.lk (L i) γ := by
  have hmem : ∀ t, γ t ∈ L.complement := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    have h := (ℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hs1.le⟩).2
    rw [hℓ] at h
    rw [hs]
    convert h using 2
    field_simp
  have hne : ∀ u t, L i u ≠ γ t := fun u t => (L.mem_complement (γ t)).1 (hmem t) i u
  have key := Knot.toAdd_linkingHom_mul ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i) hγ
    hne (ℓ.map (L.complementInclusion i).continuous) hℓ
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, ← key, mul_div_cancel_right₀ _ hpi,
    round_intCast]
  rfl

/-- There is a homomorphism from the group of a link to `ℤⁿ` whose value on the class of a loop
traced by a smooth closed curve is the vector of its linking numbers with the components. -/
theorem exists_hom : ∃ φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
      Function.Periodic γ (2 * Real.pi) →
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
          Multiplicative.ofAdd fun i => Knot.lk (L i) γ := by
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd fun i =>
    Multiplicative.toAdd (L.componentLinkingHom i x g)) fun a b => ?_, fun γ ℓ hγ hp hℓ => ?_⟩
  · simp only [map_mul]
    rfl
  · exact congrArg Multiplicative.ofAdd (funext fun i =>
      toAdd_componentLinkingHom L x i (hγ.of_le (by exact_mod_cast le_top)) hp hℓ)

/-- Every element of the fundamental group of an open set of a normed space is the class of a loop
traced by a smooth closed curve of period `2π`. -/
theorem exists_closedCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : TopologicalSpace.Opens E) (x : V) (g : FundamentalGroup V x) :
    ∃ (γ : ℝ → E) (ℓ : Path x x), ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ s : I, (ℓ s : E) = γ (2 * Real.pi * s)) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = g := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨f, hf, hf0, hf1, hfV, l', hl', hfl, hhom⟩ := FarTopology.Rank.exists_smooth_loop
    V.isOpen (l.map continuous_subtype_val) fun t => (l t).2
  obtain ⟨C, hC, hCp, hCf⟩ := Function.exists_contDiff_periodic_eqOn
    (F := fun t => f (2 * t - 1 / 2)) (by fun_prop) (T := 1) (η := 1 / 4) (by norm_num)
    (by norm_num) fun t ht => by
      rw [abs_le] at ht
      rw [hf1 _ (by linarith), hf0 _ (by linarith)]
  let φ : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1 / 2)
  have hφ : Continuous φ := continuous_projIcc.comp (by fun_prop)
  have hφ0 : φ 0 = 0 := Set.projIcc_of_le_left _ (by norm_num)
  have hφ1 : φ 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)
  have hval : ∀ s : I, f (φ s) = C s := fun s => by
    rw [hCf s ⟨by linarith [s.2.1], by linarith [s.2.2]⟩]
    show f (max 0 (min 1 (2 * (s : ℝ) - 1 / 2))) = _
    rcases le_total (2 * (s : ℝ) - 1 / 2) 0 with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, hf0 _ le_rfl, hf0 _ h]
    · rcases le_total 1 (2 * (s : ℝ) - 1 / 2) with h' | h'
      · rw [min_eq_left h', max_eq_right zero_le_one, hf1 _ le_rfl, hf1 _ h']
      · rw [min_eq_right h', max_eq_right h]
  let ℓ : Path x x := (l'.subtypeMk hl').reparam φ hφ hφ0 hφ1
  refine ⟨fun t => C ((2 * Real.pi)⁻¹ * t), ℓ, by fun_prop, fun t => ?_, fun s => ?_, ?_⟩
  · beta_reduce
    rw [mul_add, inv_mul_cancel₀ (by positivity), hCp]
  · show l' (φ s) = C ((2 * Real.pi)⁻¹ * (2 * Real.pi * s))
    rw [hfl, hval, inv_mul_cancel_left₀ (by positivity)]
  · have h1 : l.Homotopic ℓ := hhom.trans ⟨Path.Homotopy.reparam _ φ hφ hφ0 hφ1⟩
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.fromPath (FundamentalGroup.toPath g)
    rw [← hl]
    exact congrArg _ (Quotient.sound h1).symm

/-- Two homomorphisms from the group of a link to `ℤⁿ` with the linking numbers as values on smooth
closed curves are equal. -/
theorem hom_unique {φ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)}
    (hφ : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
      Function.Periodic γ (2 * Real.pi) →
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
          Multiplicative.ofAdd fun i => Knot.lk (L i) γ)
    (hψ : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
      Function.Periodic γ (2 * Real.pi) →
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
          Multiplicative.ofAdd fun i => Knot.lk (L i) γ) : φ = ψ := by
  ext1 g
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := exists_closedCurve L.complement x g
  rw [hφ γ ℓ hγ hp hℓ, hψ γ ℓ hγ hp hℓ]

end Published3.LinkingVector
