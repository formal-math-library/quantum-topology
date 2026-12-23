import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.Homological.HalfTwistWinding
import Canon.Lemmas.Braid.Homological.Transfer
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso
import Canon.StandardForms.LawrenceKrammer.Proofs.Transported

/-!
# The total winding number of a braid of the disc is its exponent sum

`Braid.discWinding P` counts the half turns that the marked points `P` of the disc make round each
other along a braid, a mapping class of the disc. On Artin's braid group, whose generators are the
half twists of two neighbouring points, it is the exponent sum `Braid.BraidGroup.exponentSum`.

## Main results

* `Published2.Links.Winding.discWinding_eq_exponentSum`: the two agree for the standard punctures.
* `Published2.Links.Winding.exists_mulEquiv_discWinding`: they agree for any finite set of
  punctures.
-/

open Metric Braid

namespace Published2.Links.Winding

variable {P Q : Finset (ball (0 : ℂ) 1)} {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- **The total winding number is the exponent sum.** For the disc with its `n` standard punctures
the total winding number of a braid is the exponent sum of the corresponding element of Artin's
braid group, under any homomorphism that sends the generators to the half twists. -/
theorem discWinding_eq_exponentSum {n : ℕ}
    {f : BraidGroup n →* DiscBraidGroup (standardPunctures n)}
    (hf : ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i)) (b : BraidGroup n) :
    discWinding (standardPunctures n) (f b) = BraidGroup.exponentSum n b := by
  have h : (discWinding (standardPunctures n)).comp f = BraidGroup.exponentSum n := by
    ext i
    rw [MonoidHom.comp_apply, hf, discWinding_mk_halfTwist, BraidGroup.exponentSum,
      BraidGroup.lift_σ]
  exact DFunLike.congr_fun h b

/-- The product over the pairs of points of a set is the product over the pairs of points of a set
that is mapped onto it. -/
theorem pairProd_comp_of_bijOn {S T : Finset ℂ} {ψ : ℂ → ℂ} (hψ : Set.BijOn ψ T S) (g : ℂ → ℂ) :
    pairProd T (fun x => g (ψ x)) = pairProd S g := by
  unfold pairProd
  refine Finset.prod_nbij (fun x => (ψ x.1, ψ x.2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
    exact Finset.mem_offDiag.2 ⟨hψ.mapsTo h1, hψ.mapsTo h2, fun h => h3 (hψ.injOn h1 h2 h)⟩
  · intro x hx y hy hxy
    obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hx)
    obtain ⟨h1', h2', -⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hy)
    exact Prod.ext (hψ.injOn h1 h1' (congrArg Prod.fst hxy))
      (hψ.injOn h2 h2' (congrArg Prod.snd hxy))
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hy)
    obtain ⟨x1, hx1, e1⟩ := hψ.surjOn h1
    obtain ⟨x2, hx2, e2⟩ := hψ.surjOn h2
    exact ⟨(x1, x2), Finset.mem_coe.2 (Finset.mem_offDiag.2
      ⟨hx1, hx2, fun h => h3 (e1.symm.trans ((congrArg ψ h).trans e2))⟩), Prod.ext e1 e2⟩

/-- The extension of a continuous map of the disc by the identity is continuous. -/
theorem continuous_ext {k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hk : Continuous k) :
    Continuous (AlexanderTrick.ext k) :=
  continuous_id.add (AlexanderTrick.continuous_disp hk)

/-- A homeomorphism that carries the marked points `P` to `Q` maps the one set onto the other. -/
theorem bijOn_ext_of_isPunctureMap (hφ : IsPunctureMap P Q φ) :
    Set.BijOn (AlexanderTrick.ext φ) (punctureFinset P) (punctureFinset Q) := by
  have hle : ∀ (R : Finset (ball (0 : ℂ) 1)), ∀ x ∈ punctures R, ‖x‖ ≤ 1 := by
    intro R x hx
    rw [← coe_punctureFinset] at hx
    exact (norm_lt_one_of_mem_punctureFinset (Finset.mem_coe.1 hx)).le
  rw [coe_punctureFinset, coe_punctureFinset]
  refine ⟨fun x hx => ?_, (AlexanderTrick.ext_injective φ.injective hφ.1).injOn, fun y hy => ?_⟩
  · rw [AlexanderTrick.ext_of_norm_le _ (hle P x hx)]
    exact (hφ.2 ⟨x, _⟩).2 hx
  · have hy1 : y ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hle Q y hy)
    have hx : ‖(φ.symm ⟨y, hy1⟩ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (φ.symm ⟨y, hy1⟩).2
    refine ⟨(φ.symm ⟨y, hy1⟩ : ℂ), ?_, ?_⟩
    · refine (hφ.2 (φ.symm ⟨y, hy1⟩)).1 ?_
      rw [Homeomorph.apply_symm_apply]
      exact hy
    · rw [AlexanderTrick.ext_of_norm_le _ hx]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy1⟩)

/-- The total winding number does not change when the disc is carried onto itself by a homeomorphism
that fixes the boundary circle and takes the marked points along. -/
theorem discWinding_conj (hφ : IsPunctureMap P Q φ) (h : discHomeoGroup P) :
    discWinding Q (QuotientGroup.mk ⟨φ * h.1 * φ⁻¹, hφ.conj_mem h.2⟩) =
      discWinding P (QuotientGroup.mk h) := by
  have hfix := h.2.1
  have hG : Continuous fun p : unitInterval × unitInterval => pairProd (punctureFinset P) fun x =>
      AlexanderTrick.family φ ((p.1 : ℝ), AlexanderTrick.family h.1 ((p.2 : ℝ), x)) := by
    refine continuous_pairProd _ fun x => ?_
    refine (AlexanderTrick.continuous_family φ.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ?_)
    exact (AlexanderTrick.continuous_family h.1.continuous).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
  have h0 : ∀ p : unitInterval × unitInterval, (pairProd (punctureFinset P) fun x =>
      AlexanderTrick.family φ ((p.1 : ℝ), AlexanderTrick.family h.1 ((p.2 : ℝ), x))) ≠ 0 :=
    fun p => pairProd_ne_zero ((AlexanderTrick.family_injective φ.injective hφ.1 (p.1 : ℝ)).comp
      (AlexanderTrick.family_injective h.1.injective hfix (p.2 : ℝ))).injOn
  have hb := Complex.logChange_boundary hG h0
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, AlexanderTrick.family_zero,
    AlexanderTrick.family_one] at hb
  have htop : (fun s : unitInterval => pairProd (punctureFinset P) fun x =>
      AlexanderTrick.family φ ((s : ℝ), AlexanderTrick.ext h.1 x)) =
      fun s : unitInterval => pairProd (punctureFinset P) fun x =>
        AlexanderTrick.family φ ((s : ℝ), x) :=
    funext fun s => pairProd_comp (bijOn_ext_of_mem h.2) fun x =>
      AlexanderTrick.family φ ((s : ℝ), x)
  rw [htop, add_comm, add_left_inj] at hb
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → AlexanderTrick.ext φ.symm z = z := fun z hz =>
    AlexanderTrick.ext_of_one_le hφ.symm.1 hz.ge
  refine (discWinding_mk_of_family _ (Φ := fun q : unitInterval × ℂ => AlexanderTrick.ext φ
    (AlexanderTrick.family h.1 ((q.1 : ℝ), AlexanderTrick.ext φ.symm q.2))) ?_ ?_ ?_ ?_ ?_ ?_
    (n := windingOfHomeo P h.1) ?_).trans (discWinding_mk P h).symm
  · exact (continuous_ext φ.continuous).comp ((AlexanderTrick.continuous_family h.1.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_ext φ.symm.continuous).comp continuous_snd)))
  · exact fun s z hz => AlexanderTrick.norm_ext_le _ (AlexanderTrick.norm_family_le hfix s.2.1 s.2.2
      (AlexanderTrick.norm_ext_le _ hz))
  · exact fun s => ((AlexanderTrick.ext_injective φ.injective hφ.1).comp
      ((AlexanderTrick.family_injective h.1.injective hfix (s : ℝ)).comp
        (AlexanderTrick.ext_injective φ.symm.injective hφ.symm.1))).injOn
  · intro s z hz
    simp only
    rw [hinv z hz, AlexanderTrick.family_of_norm_eq_one hfix s.2.1 s.2.2 hz,
      AlexanderTrick.ext_of_one_le hφ.1 hz.ge]
  · intro z hz
    simp only [Set.Icc.coe_zero, AlexanderTrick.family_zero]
    rw [← AlexanderTrick.ext_comp hφ.1 hφ.symm.1, Homeomorph.self_comp_symm]
    exact AlexanderTrick.ext_id z
  · intro z
    simp only [Set.Icc.coe_one, AlexanderTrick.family_one]
    rw [← AlexanderTrick.ext_comp hfix hφ.symm.1, ← AlexanderTrick.ext_comp hφ.1 ?_,
      AlexanderTrick.ext_of_norm_le _ (mem_closedBall_zero_iff.1 z.2)]
    · rfl
    · intro x hx
      rw [Function.comp_apply, hφ.symm.1 x hx, hfix x hx]
  · rw [← logChange_alexanderCurve_of_mem h.2]
    refine Eq.trans (congrArg Complex.logChange (funext fun s => ?_)) hb
    exact pairProd_comp_of_bijOn (bijOn_ext_of_isPunctureMap hφ.symm) fun x =>
      AlexanderTrick.ext φ (AlexanderTrick.family h.1 ((s : ℝ), x))

/-- **The total winding number is the exponent sum for any punctures.** For every finite set `P` of
`n` marked points of the open unit disc there is a homeomorphism `φ` of the closed disc that fixes
the boundary circle and carries the standard punctures to `P`, and an isomorphism from Artin's braid
group to the braid group of the disc with the marked points `P` that sends the generators to the
half twists carried along by `φ`. It sends the exponent sum to the total winding number. -/
theorem exists_mulEquiv_discWinding {n : ℕ} (hP : P.card = n) :
    ∃ (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
      (hφ : IsPunctureMap (standardPunctures n) P φ) (e : BraidGroup n ≃* DiscBraidGroup P),
      (∀ i, e (BraidGroup.σ i) =
        QuotientGroup.mk ⟨φ * (halfTwist n i).1 * φ⁻¹, hφ.conj_mem (halfTwist n i).2⟩) ∧
      ∀ b, discWinding P (e b) = BraidGroup.exponentSum n b := by
  obtain ⟨φ, hφ⟩ := exists_isPunctureMap (P := standardPunctures n) (Q := P)
    ((standardPunctures_card n).trans hP.symm)
  obtain ⟨c, hc⟩ := StandardForms.LawrenceKrammer.exists_conjEquiv hφ
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_bijective n
  refine ⟨φ, hφ, (MulEquiv.ofBijective f hf).trans c, fun i => ?_, fun b => ?_⟩
  · rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply, hσ, hc]
  · rw [MulEquiv.trans_apply, MulEquiv.ofBijective_apply, ← discWinding_eq_exponentSum hσ]
    induction f b using QuotientGroup.induction_on with
    | H h => rw [hc, discWinding_conj hφ]

end Published2.Links.Winding
