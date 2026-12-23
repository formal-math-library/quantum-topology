/-
The pattern of a knot in space with four rings, from its crossings with their discs.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.TubeCrossings
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LinkPattern
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TubeLoops
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistComplement

/-!
# The pattern of a knot with four rings in space

The crossings of a knot with the discs of its four rings decide the linking numbers and the class of
the knot in the complement of two of the rings.  For the word `ringedWord` the group of the link has
the pattern of `FurtherProofs.HaydenSundberg.Pattern`.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.exists_pattern`
-/

noncomputable section

open Set FundamentalGroup Knot Function
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

namespace IsTwistTubes

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {r : ℕ} {κ : Fin r → ℂ × ℝ → N} {K : Link (𝓡 3) N 1} {T : Tube K} {s : ℝ}
  (h : IsTwistTubes κ (T.circleTube 0) s) (hK : Disjoint K.carrier (twistCircles κ))
  {H : Type*} [Group H] {x : Fin r → H} {Ψ : ∀ a b : N, Path a b → H}
  (hΨ : IsCrossingCocycle κ x Ψ) {y : (ringLink h.isTwistSites hK).complement}
  {φ : FundamentalGroup (ringLink h.isTwistSites hK).complement y →* H}
  (hφ : ∀ (γ : C(Circle, (ringLink h.isTwistSites hK).complement)) g, RepresentsLoop g γ →
    IsConj (φ g) (VanKampen.segOn Ψ (fun s => (γ (Circle.exp s) : N)) 0 (2 * Real.pi))⁻¹)
include hΨ hφ

/-- A homomorphism that reads off crossings, on the meridian of a ring. -/
theorem isConj_meridianLoop_succ (i : Fin r)
    {g : FundamentalGroup (ringLink h.isTwistSites hK).complement y}
    (hg : RepresentsLoop g (meridianLoop (h.ringTube hK) i.succ)) : IsConj (φ g) (x i) := by
  have h1 := hφ _ g hg
  simp only [coe_meridianLoop, h.circleTube_ringTube hK] at h1
  have h2 := h.segOn_meridian_ring hΨ i
  rwa [show VanKampen.segOn Ψ (fun s_1 => twistTubes κ (T.circleTube 0) s
    (i.succ, (1, (Circle.exp s_1 : ℂ)))) 0 (2 * Real.pi) = (x i)⁻¹ from h2, inv_inv] at h1

/-- A homomorphism that reads off crossings, on the meridian of the knot. -/
theorem eq_one_meridianLoop_zero
    {g : FundamentalGroup (ringLink h.isTwistSites hK).complement y}
    (hg : RepresentsLoop g (meridianLoop (h.ringTube hK) 0)) : φ g = 1 := by
  have h1 := hφ _ g hg
  simp only [coe_meridianLoop, h.circleTube_ringTube hK] at h1
  rw [show VanKampen.segOn Ψ (fun s_1 => twistTubes κ (T.circleTube 0) s
    (0, (1, (Circle.exp s_1 : ℂ)))) 0 (2 * Real.pi) = 1 from h.segOn_meridian_knot hΨ,
    inv_one] at h1
  exact isConj_one_left.1 h1

/-- A homomorphism that reads off crossings, on the parallel of a ring. -/
theorem eq_one_parallelLoop_succ (i : Fin r)
    {g : FundamentalGroup (ringLink h.isTwistSites hK).complement y}
    (hg : RepresentsLoop g (parallelLoop (h.ringTube hK) i.succ)) : φ g = 1 := by
  have h1 := hφ _ g hg
  simp only [coe_parallelLoop, h.circleTube_ringTube hK] at h1
  rw [show VanKampen.segOn Ψ (fun s_1 => twistTubes κ (T.circleTube 0) s
    (i.succ, (Circle.exp s_1, (1 : ℂ)))) 0 (2 * Real.pi) = 1 from h.segOn_parallel_ring hΨ i,
    inv_one] at h1
  exact isConj_one_left.1 h1

/-- A homomorphism that reads off crossings, on the parallel of the knot. -/
theorem isConj_parallelLoop_zero {a : ℝ} {w : List (Fin r × Bool)}
    (hw : HasCrossings κ (K 0) a (a + 2 * Real.pi) w)
    {g : FundamentalGroup (ringLink h.isTwistSites hK).complement y}
    (hg : RepresentsLoop g (parallelLoop (h.ringTube hK) 0)) :
    IsConj (φ g) (FreeGroup.lift x (FreeGroup.mk w))⁻¹ := by
  have h1 := hφ _ g hg
  simp only [coe_parallelLoop, h.circleTube_ringTube hK] at h1
  refine h1.trans ?_
  have h2 : (fun t => T.circleTube 0 (Circle.exp t, 0)) = K 0 := funext fun t =>
    (T.circleTube_exp 0 t 0).trans (T.core 0 t)
  have h3 := h.isConj_segOn_parallel_knot hΨ (a := a) (w := w) (h2 ▸ hw)
  obtain ⟨c, hc⟩ := isConj_iff.1 h3
  exact isConj_iff.2 ⟨c, by rw [← hc, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]; rfl⟩

end IsTwistTubes

/-- The word of the crossings of a knot with the discs of its four rings. -/
def ringedWord : List (Fin 4 × Bool) :=
  [(0, false), (3, false), (2, true), (1, false), (0, false), (1, false), (0, false), (2, false),
    (3, true), (0, true), (2, false)]

/-- The rings whose complement shows the class of the knot. -/
def wordRings : Fin 2 ↪ Fin 4 := ⟨![0, 2], by decide⟩

/-- The automorphism of a free group that inverts the generators. -/
def invertGenerators (α : Type*) : FreeGroup α ≃* FreeGroup α :=
  MulEquiv.ofBijective (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹) <| by
    have h : ∀ w : FreeGroup α, FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹)
        (FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹) w) = w := fun w =>
      DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift fun i => (FreeGroup.of i)⁻¹).comp
        (FreeGroup.lift fun i => (FreeGroup.of i)⁻¹)) (MonoidHom.id (FreeGroup α)) fun a => by
          simp) w
    exact ⟨LeftInverse.injective h, RightInverse.surjective h⟩

/-- The image of a generator is its inverse. -/
@[simp] theorem invertGenerators_of {α : Type*} (i : α) :
    invertGenerators α (FreeGroup.of i) = (FreeGroup.of i)⁻¹ := by
  change FreeGroup.lift (fun i => (FreeGroup.of i)⁻¹) (FreeGroup.of i) = _
  exact FreeGroup.lift_apply_of

namespace IsTwistTubes

variable {κ : Fin 4 → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Tube K} {s : ℝ}
  (h : IsTwistTubes κ (T.circleTube 0) s) (hK : Disjoint K.carrier (twistCircles κ))
include h

/-- **The pattern of a knot with four rings in space.** -/
theorem exists_pattern (hU : ∀ i, (h.ringTube hK).coreFrameDet i < 0) {a : ℝ}
    (hw : HasCrossings κ (K 0) a (a + 2 * Real.pi) ringedWord)
    (y : (ringLink h.isTwistSites hK).complement) :
    ∃ P : Pattern (FundamentalGroup (ringLink h.isTwistSites hK).complement y),
      (∀ i, RepresentsLoop (P.m i)⁻¹ (meridianLoop (h.ringTube hK) i)) ∧
        ∀ i, RepresentsLoop (P.l i)⁻¹ (parallelLoop (h.ringTube hK) i) := by
  let L := ringLink h.isTwistSites hK
  let U := h.ringTube hK
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 <| by
    have h := U.isPathConnected_complementOf Finset.univ
    rwa [L.complementOf_univ] at h
  choose μ hμ using fun i => exists_representsLoop y (meridianLoop U i)
  choose l hl using fun i => exists_representsLoop y (parallelLoop U i)
  -- the meridians generate the group normally
  have hmem : ∀ (Q : Subgroup (FundamentalGroup L.complement y)) [Q.Normal] (i : Fin 5),
      (μ i)⁻¹ ∈ Q → ∀ γ : C(Circle, L.complement), (∀ z : Circle, (γ z : _) = U i (0, z)) →
        ∀ g, RepresentsLoop g γ → g ∈ Q := fun Q _ i hi γ hγ g hg => by
    have e : γ = meridianLoop U i := ContinuousMap.ext fun z => Subtype.ext <| by
      rw [hγ, coe_meridianLoop, ← Circle.exp_zero, U.circleTube_exp]
    exact Pattern.mem_of_isConj (hg.isConj (e ▸ hμ i)) ((Q.inv_mem_iff).1 hi)
  have hsites := h.isTwistSites.isDiscSites
  have htop : Subgroup.normalClosure (range fun i => (μ i)⁻¹) = ⊤ := by
    let e : Fin 0 ↪ Fin 4 := Embedding.ofIsEmpty
    obtain ⟨Ψ, hΨ⟩ := (hsites.comp e.injective).exists_isCrossingCocycle
      (FreeGroup.of : Fin 0 → FreeGroup (Fin 0))
    obtain ⟨F, -, -, hF⟩ := exists_wordHom h.isTwistSites hK U e hΨ y
    exact eq_top_iff.2 fun g _ => hF (Subgroup.normalClosure (range fun i => (μ i)⁻¹))
      (fun i _ => hmem _ i (Subgroup.subset_normalClosure ⟨i, rfl⟩)) (Subsingleton.elim _ _)
  -- two characters that agree on the meridians are equal
  have hext : ∀ f f' : FundamentalGroup L.complement y →* Multiplicative ℤ,
      (∀ i, f (μ i) = f' (μ i)) → f = f' := fun f f' hf => by
    have hle : Subgroup.normalClosure (range fun i => (μ i)⁻¹) ≤ (f / f').ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, rfl⟩
      refine (Subgroup.inv_mem_iff _).2 (div_eq_one.2 (hf i))
    ext g
    exact congrArg _ (div_eq_one.1 (hle (htop ▸ Subgroup.mem_top g)))
  -- the linking numbers with the rings
  have hlink : ∀ i : Fin 4, ∃ f : FundamentalGroup L.complement y →* Multiplicative ℤ,
      f (μ 0) = 1 ∧ (∀ j : Fin 4, f (μ j.succ) = if i = j then .ofAdd 1 else 1) ∧
      (∀ j : Fin 4, f (l j.succ) = 1) ∧ f (l 0) = .ofAdd (ringLinking i.succ) := fun i => by
    obtain ⟨Ψ, hΨ⟩ := hsites.exists_isCrossingCocycle
      (fun j : Fin 4 => if i = j then Multiplicative.ofAdd (1 : ℤ) else 1)
    obtain ⟨φ, -, hφ⟩ := hΨ.isCocycleOn.exists_monoidHom_isConj
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L.complement, _))
      (fun z => ((mem_complement_ringLink h.isTwistSites hK).1 z.2).2) y
    refine ⟨φ, h.eq_one_meridianLoop_zero hK hΨ hφ (hμ 0), fun j =>
      isConj_iff_eq.1 (h.isConj_meridianLoop_succ hK hΨ hφ j (hμ _)), fun j =>
      h.eq_one_parallelLoop_succ hK hΨ hφ j (hl _),
      (isConj_iff_eq.1 (h.isConj_parallelLoop_zero hK hΨ hφ hw (hl 0))).trans ?_⟩
    fin_cases i <;> simp [ringedWord, ringLinking] <;> rfl
  choose f hf0 hfm hfl hf using hlink
  -- the linking number with the knot
  let f₀ := L.componentLinkingHom 0 y
  have hf₀ : ∀ i : Fin 4, f₀ (l i.succ) = .ofAdd (-ringLinking i.succ) := fun i => by
    have h1 : L.componentLinkingHom i.succ y = (f i)⁻¹ := hext _ _ <| Fin.cases (by
      rw [componentLinkingHom_meridianLoop_of_ne U (Fin.succ_ne_zero i) (hμ 0), MonoidHom.inv_apply,
        hf0, inv_one]) fun j => by
      rw [MonoidHom.inv_apply, hfm]
      split_ifs with hij
      · subst hij
        exact componentLinkingHom_meridianLoop_self U (hμ _) (hU _)
      · exact (componentLinkingHom_meridianLoop_of_ne U (fun e => hij (Fin.succ_injective _ e))
          (hμ _)).trans inv_one.symm
    rw [componentLinkingHom_parallelLoop_comm U (Fin.succ_ne_zero i).symm (hl i.succ) (hl 0), h1,
      MonoidHom.inv_apply, hf]
    rfl
  -- the class of a loop in the complement of two rings
  let x : Fin 4 → FreeGroup (Fin 2) := ![.of 0, 1, .of 1, 1]
  have hx : x ∘ wordRings = FreeGroup.of := funext fun i => by fin_cases i <;> rfl
  have hx' : ∀ i ∉ range wordRings, x i = 1 := fun i hi => by
    fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · rfl
    · exact absurd ⟨1, rfl⟩ hi
    · rfl
  obtain ⟨Ψ, hΨ⟩ := (hsites.comp wordRings.injective).exists_isCrossingCocycle
    (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))
  obtain ⟨F, hFs, hF, hFk⟩ := exists_wordHom h.isTwistSites hK U wordRings hΨ y
  have hΨ' : IsCrossingCocycle κ x Ψ := .of_comp wordRings.injective hx' (hx.symm ▸ hΨ)
  let ν := invertGenerators (Fin 2)
  have hν : ∀ {g w}, IsConj (F g) w → IsConj (ν (F g⁻¹)) (ν w⁻¹) := fun {g w} hw => by
    obtain ⟨c, hc⟩ := isConj_iff.1 hw
    exact isConj_iff.2 ⟨ν c, by
      rw [← hc, ← map_inv, ← map_mul, ← map_mul, map_inv]
      simp [mul_assoc]⟩
  have hm : ∀ j : Fin 4, IsConj (ν (F (μ j.succ)⁻¹)) (ν (x j)⁻¹) := fun j =>
    hν (h.isConj_meridianLoop_succ hK hΨ' hF j (hμ _))
  have hself : f₀ (μ 0)⁻¹ = .ofAdd 1 :=
    (map_inv f₀ _).trans (congrArg _ (componentLinkingHom_meridianLoop_self U (hμ 0) (hU 0)))
  have hne : ∀ j : Fin 4, f₀ (μ j.succ)⁻¹ = 1 := fun j => (map_inv f₀ _).trans ((congrArg _
    (componentLinkingHom_meridianLoop_of_ne U (Fin.succ_ne_zero j).symm (hμ _))).trans inv_one)
  have hfi : ∀ i g, (f i)⁻¹ g⁻¹ = f i g := fun i g => by
    rw [MonoidHom.inv_apply, map_inv, inv_inv]
  refine ⟨{
    m := fun i => (μ i)⁻¹
    l := fun i => (l i)⁻¹
    normalClosure_m := htop
    linking := Fin.cases f₀ fun i => (f i)⁻¹
    linking_self := Fin.cases hself fun i => (hfi i _).trans ((hfm i i).trans (if_pos rfl))
    linking_m := Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => hne j) fun i =>
      Fin.cases (fun _ => (hfi i _).trans (hf0 i)) fun j hij =>
        (hfi i _).trans ((hfm i j).trans (if_neg fun e => hij (congrArg _ e)))
    linking_l_zero := Fin.cases (fun h => (h rfl).elim) fun i _ => (hfi i _).trans (hf i)
    linking_zero_l := Fin.cases (fun h => (h rfl).elim) fun i _ =>
      (map_inv f₀ _).trans ((congrArg _ (hf₀ i)).trans (by rw [ofAdd_neg, inv_inv]))
    linking_l := Fin.cases (fun _ h => (h rfl).elim) fun i => Fin.cases (fun _ h => (h rfl).elim)
      fun j _ _ => (hfi i _).trans (hfl i j)
    word := ν.toMonoidHom.comp F
    word_surjective := ν.surjective.comp hFs
    ker_word := fun g hg => hFk (Subgroup.normalClosure {(μ 0)⁻¹, (μ 2)⁻¹, (μ 4)⁻¹})
      (fun i hi => hmem _ i (Subgroup.subset_normalClosure ?_))
      (ν.injective (hg.trans (map_one ν).symm))
    word_m_zero := ?_
    word_m_one := ?_
    word_m_two := ?_
    word_m_three := ?_
    word_m_four := ?_
    word_l_zero := ?_ }, fun i => (inv_inv (μ i)).symm ▸ hμ i, fun i => (inv_inv (l i)).symm ▸ hl i⟩
  · fin_cases i
    · simp
    · exact absurd rfl (hi 0)
    · simp
    · exact absurd rfl (hi 1)
    · simp
  · change ν (F (μ 0)⁻¹) = 1
    rw [map_inv, h.eq_one_meridianLoop_zero hK hΨ' hF (hμ 0), inv_one, map_one]
  · simpa [ν, x] using hm 0
  · simpa [ν, x] using hm 1
  · simpa [ν, x] using hm 2
  · simpa [ν, x] using hm 3
  · simpa [ν, x, ringedWord, knotWord, pow_two, mul_assoc] using
      hν (h.isConj_parallelLoop_zero hK hΨ' hF hw (hl 0))

end IsTwistTubes

end FurtherProofs.HaydenSundberg

end
